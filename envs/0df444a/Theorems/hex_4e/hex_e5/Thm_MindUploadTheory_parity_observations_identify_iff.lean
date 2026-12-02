-- Prove2me | Theorems.hex_4e.hex_e5.Thm_MindUploadTheory_parity_observations_identify_iff
-- name    : MindUploadTheory.parity_observations_identify_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:24:53.329199+00:00
-- url     : https://prove2.me/theorems/4ee5521f-783e-5708-b850-6a202de8efeb
-- title:
--   Parity measurements determine a binary state iff the masks span
-- statement:
--   Let $s \in \mathbb{F}_2^k$ be an unknown binary state and let $m_1,\dots,m_r \in \mathbb{F}_2^k$ be measurement masks. Measurement $j$ returns the parity
--
--   $$\langle m_j, s\rangle = \sum_{i=1}^{k} m_{j,i}\, s_i \in \mathbb{F}_2 .$$
--
--   The joint measurement map $s \mapsto (\langle m_1,s\rangle,\dots,\langle m_r,s\rangle)$ is injective if and only if
--
--   $$\operatorname{span}_{\mathbb{F}_2}\{m_1,\dots,m_r\} = \mathbb{F}_2^k .$$
--
--   This generalizes the LeanNeuro example on mind-upload.com, where two parity measurements of a 3-bit state leave pairs of states indistinguishable. In the measurement pillar of the program it characterizes exactly which sets of such measurements identify every state.
--
--   **Formalization Note** $\mathbb{F}_2$ is `ZMod 2`, states are functions `Fin k → ZMod 2` and the masks form a family `Fin r → Fin k → ZMod 2`.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading', item T4, https://mind-upload.com/projects/theory/#formal-t4 . Background: LeanNeuro project, https://mind-upload.com/projects/leanneuro/#evidence-example .

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace MindUploadTheory
theorem parity_observations_identify_iff (k r : Nat) (m : Fin r → Fin k → ZMod 2) :
    Function.Injective (fun s : Fin k → ZMod 2 => fun j : Fin r => ∑ i, m j i * s i) ↔
      Submodule.span (ZMod 2) (Set.range m) = ⊤ := by sorry
end MindUploadTheory
