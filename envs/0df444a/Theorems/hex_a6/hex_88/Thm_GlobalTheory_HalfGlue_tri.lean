-- Prove2me | Theorems.hex_a6.hex_88.Thm_GlobalTheory_HalfGlue_tri
-- name    : GlobalTheory.HalfGlue.tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:28:10.802667+00:00
-- url     : https://prove2.me/theorems/a6887b3a-1602-53ff-bbef-e4382c094937
-- title:
--   Half Glue: tri
-- statement:
--   The Half Glue construction uses the tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReversedFlagLocalHeightLogFormula.lean#L15-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReversedFlagLocalHeightLogFormula.lean#L15-L53

import Mathlib
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfGlue

theorem GlobalTheory.HalfGlue.tri {R : Type} [CommRing R] {g : ℕ} (G G' T : Matrix (Fin (g + g)) (Fin (g + g)) R) (h : G' = T.transpose * G * T)
    (hG : ∀ (i : Fin g) (k : Fin (g + g)), G (Fin.castAdd g i) k = if (i : ℕ) + k = 2 * g - 1 then 1 else 0)
    (hG' : ∀ (i : Fin g) (k : Fin (g + g)), G' (Fin.castAdd g i) k = if (i : ℕ) + k = 2 * g - 1 then 1 else 0)
    (hT : ∀ (k : Fin g) (i : Fin (g + g)), (k : ℕ) < i → T i (Fin.castAdd g k) = 0) (i : Fin g) :
    (∀ k : Fin (g + g), (i : ℕ) + k < 2 * g - 1 → T (Fin.natAdd g i.rev) k = 0) ∧
      T (Fin.castAdd g i) (Fin.castAdd g i) * T (Fin.natAdd g i.rev) (Fin.natAdd g i.rev) = 1 := by sorry
