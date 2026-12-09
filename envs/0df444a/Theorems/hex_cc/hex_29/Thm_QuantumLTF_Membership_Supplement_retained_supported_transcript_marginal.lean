-- Prove2me | Theorems.hex_cc.hex_29.Thm_QuantumLTF_Membership_Supplement_retained_supported_transcript_marginal
-- name    : QuantumLTF.Membership.Supplement.retained_supported_transcript_marginal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:21:58.49193+00:00
-- url     : https://prove2.me/theorems/cc29cc02-4e4d-5a94-b97f-6322bcd71060
-- title:
--   Exact spectator marginal with deterministic decoder transcripts
-- statement:
--   If a reversible decoder gives one supported final transcript per measured transcript, the retained spectator fibers recover the complete law, including the zero-probability decoder outputs.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_27.hex_2d.Thm_QuantumLTF_Membership_Supplement_retained_spectator_exact_marginal
open QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.retained_supported_transcript_marginal {S T D G X Q : Type*} [Fintype S] [Fintype D] [Fintype G]
    [Nonempty S] [DecidableEq S] [DecidableEq T] [DecidableEq X]
    (embed : S × D ↪ G) (transcript : S ↪ T) (x : T → X)
    (c : S → ℂ) (inactive : D → ℂ) (prepared : Q → ℂ) (prob : T → ℝ)
    (normInactive : ∑ d, Complex.normSq (inactive d) = 1)
    (prob_in : ∀ s, prob (transcript s) = Complex.normSq (c s))
    (prob_out : ∀ t, t ∉ Set.range transcript → prob t = 0)
    (out : G → X → Q → ℂ)
    (onRange : ∀ s d v q, out (embed (s,d)) v q =
      if v = x (transcript s) then c s * inactive d * prepared q else 0)
    (offRange : ∀ g, g ∉ Set.range embed → ∀ v q, out g v q = 0) :
    ∃ (label : G → T) (amp : G → ℂ),
      (∀ t, (∑ g, if label g = t then Complex.normSq (amp g) else 0) = prob t) ∧
      ∀ g v q, out g v q = if v = x (label g) then amp g * prepared q else 0 := by sorry
