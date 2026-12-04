-- Prove2me | Theorems.hex_ce.hex_cf.Thm_GlobalTheory_AdSpan_Refock_map_conjTranspose_incA
-- name    : GlobalTheory.AdSpan.Refock.map_conjTranspose_incA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:53.262543+00:00
-- url     : https://prove2.me/theorems/cecfe032-5711-5ea0-a8e0-865d7338e07b
-- title:
--   Refock: map conj Transpose inc A
-- statement:
--   The Refock construction uses the map conj Transpose inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorsReframeSource.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorsReframeSource.lean#L58-L62

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.Refock
variable {D : D7} {S T : HSp D} (b : Module.Basis (Fin S.rank) D.host.E S.V)

theorem GlobalTheory.AdSpan.Refock.map_conjTranspose_incA {n : ℕ} (M : Matrix (Fin n) (Fin n) D.host.E) :
    Mᴴ.map (incA D) = ((M.map (incA D)).map (cA D))ᵀ := by sorry
