-- Prove2me | Theorems.hex_74.hex_a0.Thm_GlobalTheory_SphericalSpan_pairing_span_eq_zero
-- name    : GlobalTheory.SphericalSpan.pairing_span_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:15:24.24728+00:00
-- url     : https://prove2.me/theorems/74a04f34-00f7-58b2-80d3-6dfbfb0d841e
-- title:
--   Spherical Span: pairing span eq zero
-- statement:
--   The Spherical Span construction uses the pairing span eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L172-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L172-L179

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

theorem GlobalTheory.SphericalSpan.pairing_span_eq_zero (ρ : Representation ℂ G V) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {x y w : V}
    (hy : ∀ g, B y (ρ g x) = 0) (hw : w ∈ Submodule.span ℂ (Set.range fun g : G => ρ g x)) :
    B y w = 0 := by sorry
