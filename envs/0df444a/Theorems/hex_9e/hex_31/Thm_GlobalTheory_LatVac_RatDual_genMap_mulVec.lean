-- Prove2me | Theorems.hex_9e.hex_31.Thm_GlobalTheory_LatVac_RatDual_genMap_mulVec
-- name    : GlobalTheory.LatVac.RatDual.genMap_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:26:56.467162+00:00
-- url     : https://prove2.me/theorems/9e31683a-f27e-52a7-a2ae-891bc919d765
-- title:
--   Rat Dual: gen Map mul Vec
-- statement:
--   The Rat Dual construction uses the gen Map mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RationalHermitianRankOneLatticeSelfDual.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RationalHermitianRankOneLatticeSelfDual.lean#L74-L81

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVac GlobalTheory.LatVac.RatDual
open Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.LatVac.RatDual.genMap_mulVec (S T : HSp D) (a : D.host.E) (s' s : Fin S.rank → D.host.E)
    (t : Fin T.rank → D.host.E) :
    genMap S T a s' t *ᵥ s = (a * ∑ c, ∑ d, star (s' c) * S.gram c d * s d) • t := by sorry
