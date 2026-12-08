-- Prove2me | Theorems.hex_9f.hex_47.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_coordinates_fst_eq_zero
-- name    : PositivityTheory.SiegelWeilFormula.TBij.Adp.coordinates_fst_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:49:12.450266+00:00
-- url     : https://prove2.me/theorems/9f47b767-a76e-510a-921b-23409f5e185c
-- title:
--   Adp: coordinates fst eq zero
-- statement:
--   The Adp construction uses the coordinates fst eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/SymplecticFormCoordinates.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/SymplecticFormCoordinates.lean#L110-L120

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)

theorem PositivityTheory.SiegelWeilFormula.TBij.Adp.coordinates_fst_eq_zero {κ : Type} [Fintype κ] (τ : κ ≃ Ix d) (w : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E))
    (h : (c0 d τ w).1 = 0) : ∃ Z : Mx F E d.m d.n, w = Z * (dg d)ᵀ := by sorry
