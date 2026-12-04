-- Prove2me | Theorems.hex_b1.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_vol_eq_mass_of_indep
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.vol_eq_mass_of_indep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:10:24.84164+00:00
-- url     : https://prove2.me/theorems/b1f12073-ca18-50bd-b6d9-8c25bd95c294
-- title:
--   Genus Mass Volumes: vol eq mass of indep
-- statement:
--   The Genus Mass Volumes construction uses the vol eq mass of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PNamed.lean#L62-L68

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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.vol_eq_mass_of_indep (D : D7) (n : ℕ) (hT : VolTie D) (hI : VolSigIndep D) (hC : ClassItemsAt D n)
    (W : HSpace D.host.E) (P Q : ℕ) (hW : W.SigOK) (hs : ∀ τ, W.sig τ = (P, Q)) (hrk : W.rank = n) :
    D.vol W = massI D n := by sorry
