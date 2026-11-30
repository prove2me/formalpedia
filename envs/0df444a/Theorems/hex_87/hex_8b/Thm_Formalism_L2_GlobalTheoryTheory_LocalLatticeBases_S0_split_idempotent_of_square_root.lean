-- Prove2me | Theorems.hex_87.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_split_idempotent_of_square_root
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.split_idempotent_of_square_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:42.699282+00:00
-- url     : https://prove2.me/theorems/878b450f-754b-56a2-8a8a-e54b9e759af3
-- title:
--   S0: split idempotent of square root
-- statement:
--   The S0 construction uses the split idempotent of square root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PSplitT.lean#L181-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PSplitT.lean#L181-L247

import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.split_idempotent_of_square_root (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (α : 𝓞 E) (a b : 𝓞 F)
    (hσ : σ (α : E) = -(α : E)) (ha : (α : E) * α = algebraMap F E (a : F))
    (hab : b * b - a ∈ v.asIdeal) (hb : b ∉ v.asIdeal) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    ∃ e ∈ intV E v, e * e = e ∧ sigR σ (v.adicCompletion F) e = 1 - e := by sorry
