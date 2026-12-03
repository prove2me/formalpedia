-- Prove2me | Theorems.hex_88.hex_52.Thm_Formalism_MainNotions_N_K_TB_mem_unramified_of_coboundary
-- name    : Formalism.MainNotions.N.K.TB.mem_unramified_of_coboundary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:43:23.788159+00:00
-- url     : https://prove2.me/theorems/8852b4c3-e2c5-5c90-9df3-1c35f5d8dbf6
-- title:
--   TB: mem unramified of coboundary
-- statement:
--   The TB construction uses the mem unramified of coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemUnramifiedOfCoboundary.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemUnramifiedOfCoboundary.lean#L97-L102

import Definitions.hex_a9.hex_e4.Def_Formalism_AdmissibleDesigns_TrCMemZ1D
import Definitions.hex_2d.hex_db.Def_Formalism_AdmissibleDesigns_MemUnramifiedOfCoboundary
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
variable {O Γ M : Type} [CommRing O] [Group Γ] [AddCommGroup M] [Module O M] (ρ : Representation O Γ M)

theorem Formalism.MainNotions.N.K.TB.mem_unramified_of_coboundary (I : Subgroup Γ) (z : coZ1s ρ) (m : M) (hm : ∀ g ∈ I, (z : Γ → M) g = ρ g m - m) :
    (Submodule.mkQ _ z : H1z ρ) ∈ unrH1 ρ I := by sorry
