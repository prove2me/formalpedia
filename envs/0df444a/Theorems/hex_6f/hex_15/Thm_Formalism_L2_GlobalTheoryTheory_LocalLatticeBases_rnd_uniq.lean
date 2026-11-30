-- Prove2me | Theorems.hex_6f.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_uniq
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_uniq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:22:41.61305+00:00
-- url     : https://prove2.me/theorems/6f158000-1a1a-5982-9774-eaedfbdec2f1
-- title:
--   Local Lattice Bases: rnd uniq
-- statement:
--   The Local Lattice Bases construction uses the rnd uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L76-L89

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_uniq (S : StepLevel F E σ J T f bad) (x0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hs : RndStabTriv S x0)
    {a b : GL (Fin n) E} (ha : a ∈ UJ (σ : E →+* E) J) (hb : b ∈ UJ (σ : E →+* E) J) {k l : S.U}
    (h : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) a * x0.1 * k.1 =
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) b * x0.1 * l.1) : a = b ∧ k = l := by sorry
