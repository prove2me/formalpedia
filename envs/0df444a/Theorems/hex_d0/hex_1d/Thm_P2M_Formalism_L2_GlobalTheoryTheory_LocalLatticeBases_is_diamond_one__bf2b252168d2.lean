-- Prove2me | Theorems.hex_d0.hex_1d.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_one__bf2b252168d2
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_one__bf2b252168d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:12.888674+00:00
-- url     : https://prove2.me/theorems/d01d9246-b3af-5d35-adf0-af495068c57e
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases is diamond one  bf2b252168d2: P2 M Formalism L2 Global Theory Theory Local Lattice Bases is diamond one  bf2b252168d2
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases is diamond one  bf2b252168d2 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases is diamond one  bf2b252168d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L216-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L216-L219

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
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
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_one__bf2b252168d2 (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F))
    (hv : (T : 𝓞 F) ∈ v.asIdeal) : IsDia S v hv 1 1 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«is_diamond_one'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_one__bf2b252168d2
