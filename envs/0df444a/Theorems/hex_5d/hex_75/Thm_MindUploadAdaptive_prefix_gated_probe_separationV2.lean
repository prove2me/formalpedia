-- Prove2me | Theorems.hex_5d.hex_75.Thm_MindUploadAdaptive_prefix_gated_probe_separationV2
-- name    : MindUploadAdaptive.prefix_gated_probe_separationV2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:25:18.393249+00:00
-- url     : https://prove2.me/theorems/5d75ab5c-ea65-5af4-be6a-cd4ec240c7de
-- title:
--   Exact adaptive versus fixed probe requirements in a prefix-gated identification benchmark
-- statement:
--   A toy identification benchmark has one hidden binary word of length $d$. A permissible probe indexed by a binary prefix $q$ returns 1 exactly when the word starts with $q1$; it returns 0 otherwise. In particular, a probe outside the hidden branch is indistinguishable from a negative response on that branch.
--
--   Prove two claims. First, an adaptive experiment recovers the word in $d$ probes by querying the prefix already recovered, appending the returned bit each time. Second, a fixed set of probes distinguishes every pair of length-$d$ words if and only if it contains every prefix of length strictly less than $d$. Thus the minimum number of distinct fixed probes is $2^d-1$, counting all such prefixes. The Lean theorem states the exact set criterion and the correctness of the adaptive reconstruction, not a separate cardinality lemma.
--
--   This is a deterministic, noiseless benchmark for the value of choosing model-discriminating interventions after earlier outcomes. It does not claim this adaptive advantage for arbitrary stimuli, experimental budgets, or biological systems.
-- source:
--   mind-upload.com Research guide, Six experiments built from the literature, item 3 (R05–R06): select interventions at which candidate rules make different predictions, https://mind-upload.com/action.html . The prefix-gated query model is an explicitly synthetic example, not a claim about empirical learning rules.

import Definitions.hex_2b.hex_bd.Def_MindUploadAdaptive_prefixGatedProbeDecode
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

namespace MindUploadAdaptive
theorem prefix_gated_probe_separationV2 (d : ℕ) :
    (∀ xs : List Bool, xs.length = d → decode d (probe xs) = xs) ∧
    (∀ S : Set (List Bool),
      (∀ xs ys : List Bool, xs.length = d → ys.length = d →
        (∀ q ∈ S, probe xs q = probe ys q) → xs = ys) ↔
      (∀ p : List Bool, p.length < d → p ∈ S)) := by sorry
end MindUploadAdaptive
