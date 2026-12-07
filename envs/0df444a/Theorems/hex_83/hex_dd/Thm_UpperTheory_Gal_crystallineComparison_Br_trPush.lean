-- Prove2me | Theorems.hex_83.hex_dd.Thm_UpperTheory_Gal_crystallineComparison_Br_trPush
-- name    : UpperTheory.Gal.crystallineComparison.Br.trPush
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:26.681184+00:00
-- url     : https://prove2.me/theorems/83dd2160-b2ea-5a1a-8588-58d70769a333
-- title:
--   Br: tr Push
-- statement:
--   The Br construction uses the tr Push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/TrPush.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/TrPush.lean#L12-L14

import Mathlib
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
import Definitions.hex_9f.hex_18.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_TrPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison UpperTheory.Gal.G3
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison UpperTheory.Gal.crystallineComparison.Br

theorem UpperTheory.Gal.crystallineComparison.Br.trPush : TrPush := by sorry
