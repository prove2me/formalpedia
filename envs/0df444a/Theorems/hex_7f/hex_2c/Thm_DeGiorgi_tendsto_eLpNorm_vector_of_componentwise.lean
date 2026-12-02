-- Prove2me | Theorems.hex_7f.hex_2c.Thm_DeGiorgi_tendsto_eLpNorm_vector_of_componentwise
-- name    : DeGiorgi.tendsto_eLpNorm_vector_of_componentwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:00:37.507123+00:00
-- url     : https://prove2.me/theorems/7f2c708f-14f0-5c64-b70d-6d79719669f1
-- title:
--   De Giorgi: tendsto e Lp Norm vector of componentwise
-- statement:
--   The De Giorgi construction uses the tendsto e Lp Norm vector of componentwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/CoefficientOperator.lean#L334-L357
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/CoefficientOperator.lean#L334-L357

import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.tendsto_eLpNorm_vector_of_componentwise
    {Ω : Set E} {g : E → E} {gseq : ℕ → E → E}
    (hcomp_mem : ∀ n : ℕ, ∀ i : Fin d,
      MemLp (fun x => gseq n x i - g x i) 2 (volume.restrict Ω))
    (hcomp : ∀ i : Fin d,
      Tendsto (fun n => eLpNorm (fun x => gseq n x i - g x i) 2 (volume.restrict Ω))
        atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (fun x => gseq n x - g x) 2 (volume.restrict Ω))
      atTop (nhds 0) := by sorry
