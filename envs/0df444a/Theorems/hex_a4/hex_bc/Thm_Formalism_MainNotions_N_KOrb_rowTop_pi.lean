-- Prove2me | Theorems.hex_a4.hex_bc.Thm_Formalism_MainNotions_N_KOrb_rowTop_pi
-- name    : Formalism.MainNotions.N.KOrb.rowTop_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:43:52.674266+00:00
-- url     : https://prove2.me/theorems/a4bc4305-766d-5ff2-8d58-fc235fd8f244
-- title:
--   KOrb: row Top pi
-- statement:
--   The KOrb construction uses the row Top pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L383-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L383-L391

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

theorem Formalism.MainNotions.N.KOrb.rowTop_pi {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {w : ℕ}
    (hn : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i)) (n : Type) [Finite n] :
    letI := K.Topo.fracTopology (D.nd.O i)
    ∀ c : ↥(Γn i dc w) → (n → FractionRing (D.nd.O i)),
      Continuous (fun g => (show TrV (eK (D.nbr i _ hn)) (n → FractionRing (D.nd.O i)) from
        c (Br.iota D.nbr i _ hn g))) → Continuous c := by sorry
