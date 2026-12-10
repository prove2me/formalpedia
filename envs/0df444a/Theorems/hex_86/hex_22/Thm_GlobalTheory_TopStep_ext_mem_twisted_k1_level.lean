-- Prove2me | Theorems.hex_86.hex_22.Thm_GlobalTheory_TopStep_ext_mem_twisted_k1_level
-- name    : GlobalTheory.TopStep.ext_mem_twisted_k1_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:10:24.112402+00:00
-- url     : https://prove2.me/theorems/8622c64b-0417-5127-a597-b384db2c6f32
-- title:
--   Top Step: ext mem twisted k1 level
-- statement:
--   The Top Step construction uses the ext mem twisted k1 level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockExtMemTwistedK1.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockExtMemTwistedK1.lean#L11-L37

import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_99.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockExtMemTwistedK1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
open GlobalTheory GlobalTheory.TopStep

theorem GlobalTheory.TopStep.ext_mem_twisted_k1_level : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)),
    ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 → ∀ {N n : ℕ} (hN : N = n + 1) (r b c : ℕ), n = r + b →
    ∀ j : GLint E n P, redGL n P j ∈ HQ (𝓞 E ⧸ P.asIdeal) n r b → extI hN P j ∈ twK1H P N r c := by sorry
