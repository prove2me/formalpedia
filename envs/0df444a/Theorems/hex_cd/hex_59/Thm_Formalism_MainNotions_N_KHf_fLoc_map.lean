-- Prove2me | Theorems.hex_cd.hex_59.Thm_Formalism_MainNotions_N_KHf_fLoc_map
-- name    : Formalism.MainNotions.N.KHf.fLoc_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:42.344166+00:00
-- url     : https://prove2.me/theorems/cd59d040-a7f6-5032-a5d8-107f8c604018
-- title:
--   KHf: f Loc map
-- statement:
--   The KHf construction uses the f Loc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L513-L523
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L513-L523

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

theorem Formalism.MainNotions.N.KHf.fLoc_map (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M) (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V)
    (f : M →ₗ[D.nd.O i] V) (hf : ∀ g m, f (ρM g m) = ρ g (f m)) (c : ↥(Γn i dc n) → M)
    (hc : c ∈ fPre i dc n (locRep ρM) mkK) : (fun g => f (c g)) ∈ fZ i dc n ρ := by sorry
