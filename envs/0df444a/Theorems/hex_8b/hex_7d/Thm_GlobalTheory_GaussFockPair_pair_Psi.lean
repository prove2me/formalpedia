-- Prove2me | Theorems.hex_8b.hex_7d.Thm_GlobalTheory_GaussFockPair_pair_Psi
-- name    : GlobalTheory.GaussFockPair.pair_Psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:07.919466+00:00
-- url     : https://prove2.me/theorems/8b7dd48d-5348-559d-a2a8-0e23e9221e1f
-- title:
--   Gauss Fock Pair: pair Psi
-- statement:
--   The Gauss Fock Pair construction uses the pair Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveComplexStructureDarbouxPair.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveComplexStructureDarbouxPair.lean#L27-L33

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_69.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquations
import Definitions.hex_e1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSympNegOne
import Definitions.hex_84.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCartanInvolutionInvariantAndPositiveStatement
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GaussFockPair
open GlobalTheory.GaussFockJ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.GaussFockPair.pair_Psi {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (u v : Matrix (Fin n) (Fin d) (AE F E)) :
    GlobalTheory.GaussLine.pairInf F (Fin n × Fin d) (Psi M u).1 (Psi M v).2 -
                 GlobalTheory.GaussLine.pairInf F (Fin n × Fin d) (Psi M v).1 (Psi M u).2 =
      Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
        (evI F (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) u v)) := by sorry
