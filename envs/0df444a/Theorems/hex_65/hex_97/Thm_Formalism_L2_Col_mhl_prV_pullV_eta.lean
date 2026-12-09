-- Prove2me | Theorems.hex_65.hex_97.Thm_Formalism_L2_Col_mhl_prV_pullV_eta
-- name    : Formalism.L2.Col.mhl_prV_pullV_eta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:04:15.221894+00:00
-- url     : https://prove2.me/theorems/6597b765-1c8f-5c3c-8a9f-83c11740d9c9
-- title:
--   Col: mhl pr V pull V eta
-- statement:
--   The Col construction uses the mhl pr V pull V eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L306-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L306-L318

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.mhl_prV_pullV_eta (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (v : HeightOneSpectrum (𝓞 F)) {π : 𝓞 E} (hπ0 : π ≠ 0)
    (k : ℕ) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (z : Fin n → E) (i : Fin n) :
    prV (E := E) v (pullV (x * ((mhlEta hc n v hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) z i) =
      prV (E := E) v (iA F E ((mhlDiag n π k i)⁻¹) * pullV x z i) := by sorry
