-- Prove2me | Theorems.hex_68.hex_ca.Thm_P2M_PositivityTheory_SiegelWeilFormula_TBij_incM_one__1678d82861ba
-- name    : P2M_PositivityTheory_SiegelWeilFormula_TBij_incM_one__1678d82861ba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:51:17.956532+00:00
-- url     : https://prove2.me/theorems/68ca7fdc-ac5d-52ff-ae8b-20da82998407
-- title:
--   P2 M Positivity Theory Siegel Weil Formula TBij inc M one  1678d82861ba: P2 M Positivity Theory Siegel Weil Formula TBij inc M one  1678d82861ba
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula TBij inc M one  1678d82861ba construction uses the P2 M Positivity Theory Siegel Weil Formula TBij inc M one  1678d82861ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/SySmulRight.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/SySmulRight.lean#L50-L51

import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Theorems.hex_3e.hex_b6.Thm_P2M_GlobalTheory_ArchUniq_Coord_incM_one__6e658920b2f8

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

theorem P2M_PositivityTheory_SiegelWeilFormula_TBij_incM_one__1678d82861ba {α : Type} [DecidableEq α] : incM F (1 : Matrix α α E) = 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«TBij».«incM_one'» := P2M_PositivityTheory_SiegelWeilFormula_TBij_incM_one__1678d82861ba
