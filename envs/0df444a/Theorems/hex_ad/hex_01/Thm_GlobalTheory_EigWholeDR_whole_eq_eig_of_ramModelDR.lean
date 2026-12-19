-- Prove2me | Theorems.hex_ad.hex_01.Thm_GlobalTheory_EigWholeDR_whole_eq_eig_of_ramModelDR
-- name    : GlobalTheory.EigWholeDR.whole_eq_eig_of_ramModelDR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:49:42.341657+00:00
-- url     : https://prove2.me/theorems/ad01461d-bdd5-55dc-9542-e23b159d3721
-- title:
--   Eig Whole DR: whole eq eig of ram Model DR
-- statement:
--   The Eig Whole DR construction uses the whole eq eig of ram Model DR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeVandermondeSum.lean#L167-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeVandermondeSum.lean#L167-L186

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousSides
import Definitions.hex_8d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelDR
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedModelDeRhamOfHeightAlterationStatement
import Definitions.hex_4f.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeVandermondeSum
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.CovTestDR GlobalTheory.EigWhole
open GlobalTheory GlobalTheory.EigWholeDR
open GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Mean4 GlobalTheory.Published GlobalTheory.FlagAr
variable {D : D7} (O : Setup D)

theorem GlobalTheory.EigWholeDR.whole_eq_eig_of_ramModelDR : RamModelDR → Hypotheses2 → HypothesesH → RegularAlteration →
    OnObj fun D O _ _ _ _ => ∀ R : ℝ, 2 ≤ R →
      O.Y.arMix ∅ R 1 (X (Sum.inr (false, 2)) * DV.tagDR D.what₂.Tau O.Y.N
        (lamA D.what₂.Tau O.Y.N O.Y.j ^ (dimGr D.what₂.Tau O.Y.N O.Y.j - 1) *
          (fibPt D.what₂.Tau O.Y.N O.Y.j - vdmCl D.what₂.Tau O.Y.N O.Y.j))) =
      O.Y.arDeg ∅ R ((∑ τ, (pSum τ 2 : Pol D.what₂.Tau O.Y.N)) *
        (lamA D.what₂.Tau O.Y.N O.Y.j ^ (dimGr D.what₂.Tau O.Y.N O.Y.j - 1) *
          (fibPt D.what₂.Tau O.Y.N O.Y.j - vdmCl D.what₂.Tau O.Y.N O.Y.j))) := by sorry
