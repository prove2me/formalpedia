-- Prove2me | Theorems.hex_5d.hex_18.Thm_Formalism_MainNotions_TestSideCounting_map_OpCl
-- name    : Formalism.MainNotions.TestSideCounting.map_OpCl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:12:44.370884+00:00
-- url     : https://prove2.me/theorems/5d18e2ae-25a0-5f24-ba15-35d5b48a890d
-- title:
--   Test Side Counting: map Op Cl
-- statement:
--   The Test Side Counting construction uses the map Op Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FirstWeightLeConductor.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FirstWeightLeConductor.lean#L36-L53

import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Th0 Lin Aa kapR kap thF)
open Formalism.L2.G.Model.TS (fockR)
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det kp_lamAt_antitone)

theorem Formalism.MainNotions.TestSideCounting.map_OpCl {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {n' k : ℕ} (TT : Finset (Fin n')) (c : ℕ)
    (G : MvPolynomial (Fin n' × Fin k) R) :
    ∀ f ∈ OpCl TT c (Submodule.span R {G}), map φ f ∈ OpCl TT c (Submodule.span R' {map φ G}) := by sorry
