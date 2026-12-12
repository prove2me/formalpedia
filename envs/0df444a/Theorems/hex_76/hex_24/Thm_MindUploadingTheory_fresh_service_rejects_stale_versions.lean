-- Prove2me | Theorems.hex_76.hex_24.Thm_MindUploadingTheory_fresh_service_rejects_stale_versions
-- name    : MindUploadingTheory.fresh_service_rejects_stale_versions
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:57:09.157946+00:00
-- url     : https://prove2.me/theorems/762428f6-42ab-5fc2-acee-5cc6459241b7
-- title:
--   Only the current protected epoch can commit
-- statement:
--   A protected service invocation is rejected exactly when its supplied version is different from the current nonrollback epoch. A copied current version can race for one commit, but after that atomic commit all requests carrying that old version are stale.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C23. Explicit trusted-service model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators

namespace MindUploadingTheory

theorem fresh_service_rejects_stale_versions {S I O : Type}
    (F : S → I → S × O) (epoch version : ℕ) (s : S) (input : I) :
    (mutFreshStep F (epoch, s) (version, input)).2 = none ↔ version ≠ epoch := by sorry

end MindUploadingTheory
