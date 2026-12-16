-- Prove2me | Theorems.hex_b2.hex_35.Thm_GlobalTheory_SepPer_AdelicFromReal_unitaryEmbedding_fixes_vectors
-- name    : GlobalTheory.SepPer.AdelicFromReal.unitaryEmbedding_fixes_vectors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:41:49.24541+00:00
-- url     : https://prove2.me/theorems/b2358754-238d-5e20-bab0-cd457bdf495c
-- title:
--   Adelic From Real: unitary Embedding fixes vectors
-- statement:
--   The Adelic From Real construction uses the unitary Embedding fixes vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentPeriodAdelicClausesOfReal.lean#L85-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentPeriodAdelicClausesOfReal.lean#L85-L102

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableScalarActionMultiplicityMapValuesStatement
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryHaarEqMapProdRealFiniteStatement
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruencePreimageVolumeFiniteStatement
import Definitions.hex_f7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIdealSmulAdelicPointRationalLatticeStatement
import Definitions.hex_e9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentPeriodAdelicClausesOfReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ec.hex_27.Thm_GlobalTheory_UnitaryEmbeddingGroup_unitaryEmbedding_fixes_vectors
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.AdelicFromReal
variable {D : D7}

theorem GlobalTheory.SepPer.AdelicFromReal.unitaryEmbedding_fixes_vectors {Y V : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData Y V c ε) (h : GA D Y) (j : Fin c) :
    mt V (stabilizerEmbedding d h) *ᵥ ratV (fun i => d.a i j) = ratV (fun i => d.a i j) := by sorry
