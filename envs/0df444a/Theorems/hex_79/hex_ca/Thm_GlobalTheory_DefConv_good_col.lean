-- Prove2me | Theorems.hex_79.hex_ca.Thm_GlobalTheory_DefConv_good_col
-- name    : GlobalTheory.DefConv.good_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:55:00.015183+00:00
-- url     : https://prove2.me/theorems/79ca42e8-7fc2-5c51-9b2e-1e555e64a1ce
-- title:
--   Def Conv: good col
-- statement:
--   The Def Conv construction uses the good col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PosDefOfNode.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PosDefOfNode.lean#L102-L107

import Mathlib
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ToPairMul
import Definitions.hex_ba.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralIntegrableContinuous
import Definitions.hex_08.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnFundamentalDomain
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteUnitaryCocompact
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKOContinuousAndRatInvariant
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_48.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridFiniteDatumVectorThetaFockVacuum
import Definitions.hex_6c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsOfSmoothThetaStable
import Definitions.hex_d8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariantStatement
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRationalStatement
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvarianStatement
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTopVertexFormFunctionContinuousLeftInvariantStatement
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefConv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)

theorem GlobalTheory.DefConv.good_col {t : T} {j : ℕ} (hj : j < D.R.m) (f : Sch G (.col t j))
    (hf : IsThetaFunO W.ψ (G.pS (.top t j)) (G.pT (.top t j)) f) (hpos : ∀ τ, (gramAt D (G.V (.top j)) τ).PosDef)
    {K : Subgroup (GL (Fin (G.V (.top j)).rank) (Lev.EAf D))} (hM : M.IsAt (.top j) K) : Good W M (.col t j) f := by sorry
