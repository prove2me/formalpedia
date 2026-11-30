-- Prove2me | Theorems.hex_a3.hex_22.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_isDef_of_sig
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JGD.isDef_of_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:13:53.988722+00:00
-- url     : https://prove2.me/theorems/a322a53c-19a1-4c3a-b728-1e36557055ea
-- title:
--   JGD: is Def of sig
-- statement:
--   The JGD construction uses the is Def of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L494-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L494-L540

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JGD
open Matrix NumberField

theorem Formalism.MainNotions.GlobalTheoryTheory.JGD.isDef_of_sig {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {k : ℕ}
    (σ : E →ₐ[F] E) (J : Matrix (Fin k) (Fin k) E) (hJ : UnusedSlot33.IsHerm (σ : E →+* E) J)
    (hfix : ∀ a : E, σ a = a → a ∈ (algebraMap F E).range) (hinv : ∀ a, σ (σ a) = a)
    (hconj : ∀ (τ : E →+* ℂ) a, τ (σ a) = starRingEnd ℂ (τ a))
    (hsig : ∀ τ : E →+* ℂ, Formalism.UG.HasSignature (J.map τ) k 0 ∨ Formalism.UG.HasSignature (J.map τ) 0 k) :
    UnusedSlot33.IsDef σ J := by sorry
