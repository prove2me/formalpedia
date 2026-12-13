-- Prove2me | Theorems.hex_6a.hex_42.Thm_Erdos910_Rudin_RudinSeq_abc_mem_I
-- name    : Erdos910.Rudin.RudinSeq.abc_mem_I
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:22.482269+00:00
-- url     : https://prove2.me/theorems/6a42e5ae-a366-5e97-96f1-bcd40342cdb0
-- title:
--   The special points lie in the continuum
-- statement:
--   $Q$ is a sequence of chains $\Gamma_0, \Gamma_1, \dots$ with Rudin's properties 1.2 (1)–(5) (`RudinSeq`): each $\Gamma_{n+1}^*$ lies in the interior of $\Gamma_n^*$, its links refine those of $\Gamma_n$, and the chains have the cyclic types $(a,b,c), (b,c,a), (c,a,b), \dots$. Its continuum is $I = \bigcap_n \Gamma_n^*$. Then
--   $$a \in I,\quad b \in I,\quad c \in I.$$
--
--   _Role:_ basic fact about Rudin's sequence of chains.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean#L196-L218

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.abc_mem_I : Q.a ∈ Q.I ∧ Q.b ∈ Q.I ∧ Q.c ∈ Q.I := by sorry
