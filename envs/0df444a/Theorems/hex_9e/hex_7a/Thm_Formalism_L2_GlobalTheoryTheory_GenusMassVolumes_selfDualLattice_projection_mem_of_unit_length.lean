-- Prove2me | Theorems.hex_9e.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_selfDualLattice_projection_mem_of_unit_length
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.selfDualLattice_projection_mem_of_unit_length
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:56:55.010153+00:00
-- url     : https://prove2.me/theorems/9e7a847a-3a76-5030-8648-dcd39833c443
-- title:
--   Genus Mass Volumes: self Dual Lattice projection mem of unit length
-- statement:
--   The Genus Mass Volumes construction uses the self Dual Lattice projection mem of unit length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L170-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L170-L210

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.selfDualLattice_projection_mem_of_unit_length (D : D7) (hL : LandherrSig D) (W : HSpace D.host.E) (P Q : ℕ) (hW : W.SigOK)
    (hs : ∀ τ, W.sig τ = (P, Q)) (n a b b' : ℕ) (hn : W.rank = n + 1) (hb : b ≤ n + 1) (hQ : b - a = Q)
    (hP : n + 1 - Q = P) (hb' : b' ≤ n) (hbb : ∀ i : Fin n, band n a b' i = band (n + 1) a b (Fin.castSucc i)) :
    ∃ x : W.V, W.hT x x = Formalism.BasicNotions.Examples₂.sgn (band (n + 1) a b (Fin.last n)) ∧
      ∃ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V),
        HSpace.IsIsomEmb W' W ι ∧ LinearMap.range ι = LinearMap.ker (W.hT x) ∧ W'.SigOK ∧
        (∀ τ, W'.sig τ = (n - (b' - a), b' - a)) := by sorry
