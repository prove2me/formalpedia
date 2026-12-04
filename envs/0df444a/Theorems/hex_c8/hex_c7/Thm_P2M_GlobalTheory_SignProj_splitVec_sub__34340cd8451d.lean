-- Prove2me | Theorems.hex_c8.hex_c7.Thm_P2M_GlobalTheory_SignProj_splitVec_sub__34340cd8451d
-- name    : P2M_GlobalTheory_SignProj_splitVec_sub__34340cd8451d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:17:49.047422+00:00
-- url     : https://prove2.me/theorems/c8c74067-777a-57f6-90ab-4abe8ba75b9d
-- title:
--   P2 M Global Theory Sign Proj split Vec sub  34340cd8451d: P2 M Global Theory Sign Proj split Vec sub  34340cd8451d
-- statement:
--   The P2 M Global Theory Sign Proj split Vec sub  34340cd8451d construction uses the P2 M Global Theory Sign Proj split Vec sub  34340cd8451d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviIdempotentSplitting.lean#L280-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviIdempotentSplitting.lean#L280-L282

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act parab unipRad)
open GlobalTheory.SplitFlag
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.SignProj
variable {D : D7} {V : HSp D} (Φ : WittFrame V) (u : SV (wittIndex V))

theorem P2M_GlobalTheory_SignProj_splitVec_sub__34340cd8451d {v : HeightOneSpectrum (𝓞 D.host.F)} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
    (y z : Fin V.rank → Fv D.host.F v ⊗[D.host.F] D.host.E) :
    splitVec τ (y - z) = splitVec τ y - splitVec τ z := by sorry

alias «GlobalTheory».«SignProj».«splitVec_sub'» := P2M_GlobalTheory_SignProj_splitVec_sub__34340cd8451d
