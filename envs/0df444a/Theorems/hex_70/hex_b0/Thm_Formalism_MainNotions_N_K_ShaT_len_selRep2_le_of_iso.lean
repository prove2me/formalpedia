-- Prove2me | Theorems.hex_70.hex_b0.Thm_Formalism_MainNotions_N_K_ShaT_len_selRep2_le_of_iso
-- name    : Formalism.MainNotions.N.K.ShaT.len_selRep2_le_of_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:39.902258+00:00
-- url     : https://prove2.me/theorems/70b0f8c8-3467-5185-8188-b5f5f491b0ce
-- title:
--   Sha T: len sel Rep2 le of iso
-- statement:
--   The Sha T construction uses the len sel Rep2 le of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLcH1.lean#L89-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLcH1.lean#L89-L117

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_a3.hex_60.Def_Formalism_AdmissibleDesigns_SmulEval
import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {R G M M' : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

theorem Formalism.MainNotions.N.K.ShaT.len_selRep2_le_of_iso (ρ : Representation R G M) (ρ' : Representation R G M') (h : RepIso ρ ρ')
    {V VS : Type} (J : V → Subgroup G) (JS : VS → Subgroup G)
    (D : ℕ → Subgroup G) (Iq : ∀ w, Subgroup (D w)) (qs P : Finset ℕ) :
    Module.length R ↥(selRep2 ρ J JS D (Fsha ρ D Iq qs) P) ≤
      Module.length R ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P) := by sorry
