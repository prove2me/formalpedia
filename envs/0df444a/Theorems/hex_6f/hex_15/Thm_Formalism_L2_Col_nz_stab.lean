-- Prove2me | Theorems.hex_6f.hex_15.Thm_Formalism_L2_Col_nz_stab
-- name    : Formalism.L2.Col.nz_stab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:44:23.910524+00:00
-- url     : https://prove2.me/theorems/6f15ee9d-e366-54b5-b03a-8462324e2b3a
-- title:
--   Col: nz stab
-- statement:
--   The Col construction uses the nz stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L41-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L41-L74

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} [NeZero n]
  {SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.nz_stab (a : GLG E n SG) (γ : UF E n) (h : GLG E n SG) (e : (γ, h) • nzPt a = nzPt a) :
    ∃ G : Matrix (Fin n) (Fin n) (𝓞 E), (∀ i j, algebraMap (𝓞 E) E (G i j) = γ.1 (Pi.single j 1) i) ∧
      ∀ w, (h w).1 * (a w).1 = (a w).1 * G.map (Ideal.Quotient.mk w.1.asIdeal) := by sorry
