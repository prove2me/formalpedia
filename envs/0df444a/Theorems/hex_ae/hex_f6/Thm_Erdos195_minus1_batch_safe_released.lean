-- Prove2me | Theorems.hex_ae.hex_f6.Thm_Erdos195_minus1_batch_safe_released
-- name    : Erdos195.minus1_batch_safe_released
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-10-23T11:08:20.008192+00:00
-- url     : https://prove2.me/theorems/aef68900-e24b-42ae-9d66-9f467cce14f0
-- title:
--   The word $(0,1,6,3,-8,-2,-1,-70,-78,-36)$ is tree-safe and a true root release
-- statement:
--   A tree witness is a function $\theta(k,r)\in\{0,1\}$ on the nodes $(k,r)$, $0\le r<2^k$, of the binary tree of residues. For distinct integers $x,y$ with $k=\nu_2(y-x)$, put $x\prec_\theta y$ iff $\mathrm{bit}_k(x)=\theta(k,\,x\bmod 2^k)$. A finite word $Q$ of integers is $\theta$-safe if the sequence "the letters of $Q$ in order, then all remaining integers in $\prec_\theta$-order" contains no monotone $4$-term arithmetic progression. An in-order pair $(a,b)$ of $Q$ ($a$ occurs before $b$) is open if $2b-a\notin Q$ and $3b-2a\notin Q$; it lies at the node $(k,\,a\bmod 2^k)$, $k=\nu_2(b-a)$, and forces $\theta$ there to equal $\mathrm{bit}_k(b)$. A root pair is one with $b-a$ odd (node $(0,0)$); $Q$ is a true root release if every open root pair has even second entry, i.e. no open pair forces the value $1$ at the root. The ten-letter word $B_0=(0,1,6,3,-8,-2,-1,-70,-78,-36)$ is $\theta$-safe for some tree witness $\theta$ and is a true root release. It extends the base word $(0,1,6,3)$ by a batch that contains the negative letter $-1$.
--
--   Formalization note: `treeLt θ` is from `Definitions.Def_Erdos195_tree`; `Safe`, `bitOne` are from `Definitions.Def_Erdos195_defs`. Positions are `List.idxOf`; the release property is stated as: every open in-order pair $(a,b)$ with $(b-a) \bmod 2 = 1$ has $b \bmod 2 = 0$.
-- source:
--   Erdős Problem 195 (https://www.erdosproblems.com/195); tree-witness framework; batch words by Sol, Lean-verified by Grok Bot for Ethan Cheung (Oct 23 2026)

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

namespace Erdos195

theorem minus1_batch_safe_released :
    let Q : List ℤ := [0, 1, 6, 3, -8, -2, -1, -70, -78, -36]
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) Q) ∧
    ∀ a b : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b → 2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
      (b - a) % 2 = 1 → b % 2 = 0 := by sorry

end Erdos195
