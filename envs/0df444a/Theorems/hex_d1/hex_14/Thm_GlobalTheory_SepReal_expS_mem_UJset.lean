-- Prove2me | Theorems.hex_d1.hex_14.Thm_GlobalTheory_SepReal_expS_mem_UJset
-- name    : GlobalTheory.SepReal.expS_mem_UJset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:41.636748+00:00
-- url     : https://prove2.me/theorems/d114cb96-ad57-563d-a22e-9c5df1e108fb
-- title:
--   Sep Real: exp S mem UJset
-- statement:
--   The Sep Real construction uses the exp S mem UJset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FormalDegreeLeOfNeighbourhoodVolume.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FormalDegreeLeOfNeighbourhoodVolume.lean#L14-L34

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FormalDegreeLeOfNeighbourhoodVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open scoped ContDiff
open GlobalTheory GlobalTheory.SepReal

theorem GlobalTheory.SepReal.expS_mem_UJset {m : ℕ} {ε : Fin m → Bool} {X : Mat m} (hX : X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε)) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.MainNotions.S.UJset ε := by sorry
