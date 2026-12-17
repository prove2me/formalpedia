-- Prove2me | Theorems.hex_97.hex_e3.Thm_GlobalTheory_LieSmooth_sum_smul_castLE_of_vanish
-- name    : GlobalTheory.LieSmooth.sum_smul_castLE_of_vanish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:55:22.884843+00:00
-- url     : https://prove2.me/theorems/97e330ce-bc1e-5491-8bc3-63577abe9017
-- title:
--   Lie Smooth: sum smul cast LE of vanish
-- statement:
--   The Lie Smooth construction uses the sum smul cast LE of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFlagRankSaturated.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFlagRankSaturated.lean#L43-L56

import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_6c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFlagRankSaturated
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.sum_smul_castLE_of_vanish {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ}
    (v : Fin r → V) {k : ℕ} (hk : k ≤ r) (c : Fin r → K) (hc : ∀ j : Fin r, k ≤ j.val → c j = 0) :
    ∑ j, c j • v j = ∑ j : Fin k, c (Fin.castLE hk j) • v (Fin.castLE hk j) := by sorry
