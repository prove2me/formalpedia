-- Prove2me | Theorems.hex_69.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KappaLatticeEvaluation_mem_supLat
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.mem_supLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:29.705513+00:00
-- url     : https://prove2.me/theorems/691bfe12-0d33-5111-9340-6b61c6522eec
-- title:
--   Kappa Lattice Evaluation: mem sup Lat
-- statement:
--   The Kappa Lattice Evaluation construction uses the mem sup Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean#L69-L82

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.mem_supLat (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j) (f : T.R j) :
    f ∈ supLat T j w ↔ f ∈ cuspW T j w ∧
      ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (V : CDVR) (io : T.Q.c.F →+* V.Fr) (e : ℕ),
        OverLa la V.V io e → ∀ y : IntFr (T.Q.Xo j) T.Q.c V io, y.IsAlg → 0 ≤ nval V.V e (evI y f) := by sorry
