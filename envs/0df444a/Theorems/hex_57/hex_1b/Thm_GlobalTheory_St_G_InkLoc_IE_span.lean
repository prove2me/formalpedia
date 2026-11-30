-- Prove2me | Theorems.hex_57.hex_1b.Thm_GlobalTheory_St_G_InkLoc_IE_span
-- name    : GlobalTheory.St.G.InkLoc.IE_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:09:17.157985+00:00
-- url     : https://prove2.me/theorems/571bacb9-884d-5e7a-b8be-39910d278c31
-- title:
--   Ink Loc: IE span
-- statement:
--   The Ink Loc construction uses the IE span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameConditionCharacterLocal.lean#L139-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameConditionCharacterLocal.lean#L139-L174

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.St.G.InkLoc.IE_span (v : HeightOneSpectrum (𝓞 F)) {k : ℕ} (b : Fin k → Fin n → E ⊗[F] Ad F) (T : Set (Fin k))
    {s : Fin n → E ⊗[F] v.adicCompletion F}
    (hs : s ∈ Submodule.span (intV E v) ((fun j => prVec v (b j)) '' T)) :
    (fun i => afsplitIE v (s i)) ∈ Submodule.span (OAd F E) (b '' T) := by sorry
