-- Prove2me | Theorems.hex_85.hex_2e.Thm_GlobalTheory_T_exists_lattice_automorphism_mod_halfLevel
-- name    : GlobalTheory.T.exists_lattice_automorphism_mod_halfLevel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:31.891524+00:00
-- url     : https://prove2.me/theorems/852e8bb8-bf36-5df5-8539-649646108d8e
-- title:
--   T: exists lattice automorphism mod half Level
-- statement:
--   The T construction uses the exists lattice automorphism mod half Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeAutomorphismModHalfLevelStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeAutomorphismModHalfLevelStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAutomorphismModHalfLevel
import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_a0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAutomorphismModHalfLevelStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lattice_automorphism_mod_halfLevel : ∀ (D : D7) (V : HSp D) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)), LatEmb V ι → ∀ κ ∈ GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1, ∃ γ : GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions.LevGrp Dw l, ∀ a : Dw.La, (finHom V κ).1.mulVec (finVec V (ι a)) - finVec V (ι (liftLa γ a)) ∈ AddSubgroup.closure {u | ∃ b ∈ l.Mb, ∃ z ∈ latGHat V 1, u = halfVec V b z} := by sorry
