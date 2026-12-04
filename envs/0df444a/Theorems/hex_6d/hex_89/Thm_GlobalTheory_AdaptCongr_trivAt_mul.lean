-- Prove2me | Theorems.hex_6d.hex_89.Thm_GlobalTheory_AdaptCongr_trivAt_mul
-- name    : GlobalTheory.AdaptCongr.trivAt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:08:50.441256+00:00
-- url     : https://prove2.me/theorems/6d89217b-344c-5765-82bc-253d8ac47793
-- title:
--   Adapt Congr: triv At mul
-- statement:
--   The Adapt Congr construction uses the triv At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedCongr.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedCongr.lean#L12-L32

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdaptCongr
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.Move

theorem GlobalTheory.AdaptCongr.trivAt_mul {E : Type} [Field E] [NumberField E] {n : ℕ} {Λ : GenLat E n} {a b : ℕ}
    (ha : Λ.TrivAt a) (hb : Λ.TrivAt b) : Λ.TrivAt (a * b) := by sorry
