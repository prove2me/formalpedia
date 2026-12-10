-- Prove2me | Theorems.hex_68.hex_d3.Thm_GlobalTheory_SplitFactorIdem_piece
-- name    : GlobalTheory.SplitFactorIdem.piece
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T21:14:12.560334+00:00
-- url     : https://prove2.me/theorems/68d3976d-2f22-51ad-ad17-233dd62f060a
-- title:
--   Split Factor Idem: piece
-- statement:
--   The Split Factor Idem construction uses the piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIdempotentOfSplitFactor.lean#L147-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIdempotentOfSplitFactor.lean#L147-L185

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIdempotentOfSplitFactor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFactorIdem
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.SplitFactorIdem.piece (σ : E →ₐ[F] E) (J γm : Matrix (Fin n) (Fin n) E) (t s : F)
    (pp bb bb' dd : genAlg γm)
    (hp : Formalism.UG.cT (σ : E →+* E) (pp : Matrix (Fin n) (Fin n) E) * J = J * pp)
    (hb' : Formalism.UG.cT (σ : E →+* E) (bb' : Matrix (Fin n) (Fin n) E) * J = J * bb')
    (hd : Formalism.UG.cT (σ : E →+* E) (dd : Matrix (Fin n) (Fin n) E) * J = J * dd)
    (R1 : pp * pp = pp) (R2 : pp * bb' = bb') (R3 : bb + bb' = algebraMap F _ t * pp)
    (R4 : bb * bb' = algebraMap F _ s * pp) (R5 : dd * (bb - bb') = pp)
    (a : E) (hT : algebraMap F E t = a + σ a) (hS : algebraMap F E s = a * σ a)
    (εL : genAlg γm) (hε : εL = dd * (pp * algebraMap E (genAlg γm) a - bb')) :
    εL * εL = εL ∧
      Formalism.UG.cT (σ : E →+* E) (εL : Matrix (Fin n) (Fin n) E) * J * (εL : Matrix (Fin n) (Fin n) E) = 0 := by sorry
