-- Prove2me | Theorems.hex_68.hex_b3.Thm_GlobalTheory_ConeFinVanish_symp_shiftA
-- name    : GlobalTheory.ConeFinVanish.symp_shiftA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:35:39.998615+00:00
-- url     : https://prove2.me/theorems/68b3431a-ea30-5dda-9dbf-477e1cbb0294
-- title:
--   Cone Fin Vanish: symp shift A
-- statement:
--   The Cone Fin Vanish construction uses the symp shift A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleIdentity.lean#L141-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleIdentity.lean#L141-L152

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_95.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrou
import Definitions.hex_4a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleIdentity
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeFinVanish
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeFinVanish.symp_shiftA (hcm : IsCMExt F E σ) {n d n₁ d₁ : ℕ} {JX : Matrix (Fin n) (Fin n) E}
    {JW : Matrix (Fin d) (Fin d) E} (hW : ∀ i j, σ (JW j i) = -JW i j) (H : Plane E n n₁) (H' : Plane E d d₁)
    (h : form σ JX H.x H.y = 1) (h' : form σ JW H'.x H'.y = 1) (l : (AE F E)ˣ) (t : AE F E) :
    symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JW) (shiftA H H' l)
      (t • Matrix.vecMulVec (incV F H.y) (incV F H'.x)) = Algebra.trace (AF F) (AE F E) (l.1 * cA σ t) := by sorry
