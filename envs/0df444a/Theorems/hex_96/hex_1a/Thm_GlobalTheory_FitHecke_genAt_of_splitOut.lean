-- Prove2me | Theorems.hex_96.hex_1a.Thm_GlobalTheory_FitHecke_genAt_of_splitOut
-- name    : GlobalTheory.FitHecke.genAt_of_splitOut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:24:02.5728+00:00
-- url     : https://prove2.me/theorems/961af9d4-02f8-595d-9cf8-2c6c12816521
-- title:
--   Fit Hecke: gen At of split Out
-- statement:
--   The Fit Hecke construction uses the gen At of split Out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L102-L107

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}

theorem GlobalTheory.FitHecke.genAt_of_splitOut (T : NormalizedLocalCompatibility D M) {i : D.nd.Loc} {v : PlE D.host} {k : ℕ} (hv : SplitOut D.nd i v)
    (h1 : 1 ≤ k) (h2 : k ≤ D.R.nV) :
    GenAt D (D.what₂.places.resChar (D.nd.w i)) (T.B.Qc (D.nd.j i) (D.nd.w i)) v k := by sorry
