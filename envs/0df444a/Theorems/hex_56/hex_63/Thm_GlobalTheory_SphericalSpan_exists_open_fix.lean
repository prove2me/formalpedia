-- Prove2me | Theorems.hex_56.hex_63.Thm_GlobalTheory_SphericalSpan_exists_open_fix
-- name    : GlobalTheory.SphericalSpan.exists_open_fix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:25.883399+00:00
-- url     : https://prove2.me/theorems/566394f6-d50c-5f4a-b2ac-21977ceab44f
-- title:
--   Spherical Span: exists open fix
-- statement:
--   The Spherical Span construction uses the exists open fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L134-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L134-L170

import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalEigenvectorGeneratesIrreducibleSubrepre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalSpan
variable {G V : Type} [Group G]
variable [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SphericalSpan.exists_open_fix [TopologicalSpace G] [IsTopologicalGroup G] (ρ : Representation ℂ G V)
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hc : IsCommensurated K) {x : V}
    (hx : ∀ k ∈ K, ρ k x = x) {y : V}
    (hy : y ∈ Submodule.span ℂ (Set.range fun g : G => ρ g x)) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.relIndex K ≠ 0 ∧ ∀ h ∈ H, ρ h y = y := by sorry
