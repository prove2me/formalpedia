-- Prove2me | Theorems.hex_9f.hex_6a.Thm_Formalism_MainNotions_N_KOrb_rowIn_lat
-- name    : Formalism.MainNotions.N.KOrb.rowIn_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:43:51.462646+00:00
-- url     : https://prove2.me/theorems/9f6aef7b-daba-5dba-a59e-2c36ebf1a4c3
-- title:
--   KOrb: row In lat
-- statement:
--   The KOrb construction uses the row In lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L340-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L340-L362

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.N.KOrb.rowIn_lat {t : ℕ} {d : Type} (bl : d → Fin (t + 1)) [Fintype d]
    [τK : TopologicalSpace (FractionRing (D.nd.O i))] (htop : τK = K.Topo.fracTopology (D.nd.O i))
    [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
    [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
    (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (KLat.VT (O := D.nd.O i) bl w)
      (KLat.VT (O := D.nd.O i) bl w))
    [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
    [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
    [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
    [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
    (hε : ∀ w (g : ↥(Γn i dc w)), (Dat w).ε g = epsU D.nd i (g : GE D.nd))
    (hdR : ∀ w (hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i)),
      IsDR (Br.PD D.loc D.nbr i _ hn) (repL (eK (D.nbr i _ hn)) (Dat w).ρT (Br.iota D.nbr i _ hn)))
    (w : ℕ) :
    KBKa.RowIn i dc (KLat.VT (O := D.nd.O i) bl) (KLat.VT (O := D.nd.O i) bl) Dat w := by sorry
