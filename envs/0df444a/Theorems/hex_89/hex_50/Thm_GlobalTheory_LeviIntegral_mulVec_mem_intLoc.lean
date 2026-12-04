-- Prove2me | Theorems.hex_89.hex_50.Thm_GlobalTheory_LeviIntegral_mulVec_mem_intLoc
-- name    : GlobalTheory.LeviIntegral.mulVec_mem_intLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:17:13.650671+00:00
-- url     : https://prove2.me/theorems/89500c39-6cf2-5d98-ae06-d6fb9be8436e
-- title:
--   Levi Integral: mul Vec mem int Loc
-- statement:
--   The Levi Integral construction uses the mul Vec mem int Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L229-L232

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviIntegral
open scoped Matrix TensorProduct
open Formalism.UG (cT hform)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (sigR inclR JR hR HR HA)
open GlobalTheory.TruncKer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) {V : HSpace E} {L : Submodule (𝓞 E) (Fin V.rank → E)} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.LeviIntegral.mulVec_mem_intLoc {k l : ℕ} (a : Matrix (Fin k) (Fin l) (Fv F v ⊗[F] E)) (ha : ∀ i j, a i j ∈ intLoc F E v)
    (w : Fin l → Fv F v ⊗[F] E) (hw : ∀ j, w j ∈ intLoc F E v) (i : Fin k) : (a *ᵥ w) i ∈ intLoc F E v := by sorry
