-- Prove2me | Theorems.hex_5c.hex_c4.Thm_GlobalTheory_AdelicU_Frames_exists_GL_of_components
-- name    : GlobalTheory.AdelicU.Frames.exists_GL_of_components
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:32:45.448597+00:00
-- url     : https://prove2.me/theorems/5cc4effa-51b3-5445-b3c9-d836d13a4561
-- title:
--   Frames: exists GL of components
-- statement:
--   The Frames construction uses the exists GL of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsLatticeFrameIsMajorantFrame.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsLatticeFrameIsMajorantFrame.lean#L17-L35

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]

theorem GlobalTheory.AdelicU.Frames.exists_GL_of_components (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (Fv F v ⊗[F] E)) (hb : ∀ v ∉ S, b v = 1)
    (c : ∀ w : InfinitePlace F, GL (Fin n) (w.Completion ⊗[F] E)) :
    ∃ a : GL (Fin n) (AF F ⊗[F] E), (∀ v, bc (compFin F E v) a = b v) ∧ ∀ w, bc (compInf F E w) a = c w := by sorry
