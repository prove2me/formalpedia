-- Prove2me | Theorems.hex_80.hex_9d.Thm_Formalism_L2_Col_stab0
-- name    : Formalism.L2.Col.stab0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:08.955213+00:00
-- url     : https://prove2.me/theorems/809d5b19-1d52-5349-982b-b1bcc0fe90d8
-- title:
--   Col: stab0
-- statement:
--   The Col construction uses the stab0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L390-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L390-L413

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [NumberField E] [Algebra O E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module O V] [IsScalarTower O E V]

theorem Formalism.L2.Col.stab0 [IsDomain O] [IsNoetherianRing O] [Module.IsTorsionFree O V]
    {w : Ideal O} (hw : w ≠ ⊤) {N : Submodule O V} (hN : N.FG)
    (hspan : Submodule.span E (N : Set V) = ⊤) {γ : V ≃ₗ[E] V}
    {g : ℕ} (hg : g.Prime) (hgw : (g : O) ∈ w) (hbig : finrank ℚ E * finrank E V + 1 < g)
    (h : UnipMod w N γ) (hfin : IsOfFinOrder γ) : γ = 1 := by sorry
