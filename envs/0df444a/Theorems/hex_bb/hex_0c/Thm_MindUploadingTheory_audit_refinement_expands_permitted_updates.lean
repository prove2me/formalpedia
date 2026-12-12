-- Prove2me | Theorems.hex_bb.hex_0c.Thm_MindUploadingTheory_audit_refinement_expands_permitted_updates
-- name    : MindUploadingTheory.audit_refinement_expands_permitted_updates
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:59:21.301515+00:00
-- url     : https://prove2.me/theorems/bb0c55e7-a0ba-54cf-9a61-31553d73c8a4
-- title:
--   More informative audit records weakly enlarge safe accepted updates
-- statement:
--   If the coarse audit record is a deterministic function of a finer record, every update permitted by the maximal coarse policy is also permitted by the maximal fine policy. Authenticated provenance or consent can help only insofar as it changes the observation classes in this specified way.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C24. Explicit observation-class safety model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates

namespace MindUploadingTheory

theorem audit_refinement_expands_permitted_updates
    {B V A O O' : Type}
    (G : (B × V) → A → B × V)
    (coarse : (B × V) → A → O) (fine : (B × V) → A → O')
    (forget : O' → O) (hobs : ∀ state action,
      coarse state action = forget (fine state action))
    (K : Set V) (state : B × V) (action : A) :
    coarse state action ∈ mutSafeAudit G coarse K →
      fine state action ∈ mutSafeAudit G fine K := by sorry

end MindUploadingTheory
