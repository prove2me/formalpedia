-- Prove2me | Theorems.hex_75.hex_cb.Thm_Formalism_MainNotions_N_KHf_fZ_map
-- name    : Formalism.MainNotions.N.KHf.fZ_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:38:59.428766+00:00
-- url     : https://prove2.me/theorems/75cb4dfb-5bc3-5f8d-8e08-fdf4aae7c491
-- title:
--   KHf: f Z map
-- statement:
--   The KHf construction uses the f Z map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L502-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L502-L511

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing (D.nd.O i)) W] [Module (D.nd.O i) W]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) W]
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]

theorem Formalism.MainNotions.N.KHf.fZ_map (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V) (ρ' : Representation (D.nd.O i) ↥(Γn i dc n) W)
    (f : V →ₗ[D.nd.O i] W) (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (c : ↥(Γn i dc n) → V)
    (hc : c ∈ fZ i dc n ρ) : (fun g => f (c g)) ∈ fZ i dc n ρ' := by sorry
