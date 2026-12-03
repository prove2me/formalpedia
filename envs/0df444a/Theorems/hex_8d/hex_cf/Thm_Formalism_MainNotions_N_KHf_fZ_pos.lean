-- Prove2me | Theorems.hex_8d.hex_cf.Thm_Formalism_MainNotions_N_KHf_fZ_pos
-- name    : Formalism.MainNotions.N.KHf.fZ_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:38:41.67632+00:00
-- url     : https://prove2.me/theorems/8dcfb9ba-e7cb-5073-a26c-496e56020c8a
-- title:
--   KHf: f Z pos
-- statement:
--   The KHf construction uses the f Z pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L277-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L277-L279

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
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V)
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]

theorem Formalism.MainNotions.N.KHf.fZ_pos (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) :
    fZ i dc n ρ = finZ (eK (D.nbr i _ hn)) (Br.PD D.loc D.nbr i _ hn) ρ (Br.iota D.nbr i _ hn) := by sorry
