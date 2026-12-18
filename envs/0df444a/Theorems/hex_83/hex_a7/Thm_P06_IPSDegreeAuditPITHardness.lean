-- Prove2me | Theorems.hex_83.hex_a7.Thm_P06_IPSDegreeAuditPITHardness
-- name    : P06_IPSDegreeAuditPITHardness
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:14:26.128794+00:00
-- url     : https://prove2.me/theorems/83a768f5-42fb-5801-8acd-0c3b5fdebdaf
-- title:
--   A guaranteed-valid IPS certificate whose degree-one test detects polynomial identity
-- statement:
--   For any multivariate polynomial A over F₂ in variables disjoint from x,Y₁,Y₂, define C=Y₁+Y₂+A·Y₁·(Y₁+x). As ordinary polynomial identities, C(x,u,0,0)=0 and C(x,u,x,1+x)=1. Moreover C has total degree at most one exactly when A is the zero polynomial; when A is nonzero, its total degree is deg(A)+2. Thus the algebraic core of a polynomial-identity test is embedded into degree-one auditing even on guaranteed-valid certificates for the fixed conflicting units x and ¬x. This theorem does not formalize arithmetic-circuit encodings, a running-time model, or the converse reduction from bounded-degree auditing to PIT.
-- source:
--   P06 research archive, ordinary IPS semantic-degree auditing and PIT; no originality claim.

import Definitions.hex_e7.hex_79.Def_P06_IPSPITWitnessModel

theorem P06_IPSDegreeAuditPITHardness (A : PitAuditDegreeGap.Payload) :
    PitAuditDegreeGap.zeroReplay A = 0 ∧
      PitAuditDegreeGap.nativeReplay A = 1 ∧
      ((PitAuditDegreeGap.certificate A).totalDegree ≤ 1 ↔ A = 0) ∧
      (A ≠ 0 → (PitAuditDegreeGap.certificate A).totalDegree = A.totalDegree + 2) := by sorry
