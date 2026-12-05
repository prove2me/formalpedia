-- Prove2me | Theorems.hex_7d.hex_18.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_specTensor
-- name    : WeilConjectures.Etale.TraceFlat.fibreWeight_specTensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:59.218526+00:00
-- url     : https://prove2.me/theorems/7d18b0a2-4dc8-5cc4-a7bc-3e8a67d0ca9f
-- title:
--   Fibre weights of $\operatorname{Spec}S\to\operatorname{Spec}R$ via $K\otimes_RS$
-- statement:
--   Let $R\to S$ be finite and $R\to K$ with $K$ algebraically closed (universe $0$). For a fibre point $t$ of $\operatorname{Spec}S\to\operatorname{Spec}R$ over $\operatorname{Spec}K$, the $K$-dimension of the localization of $K\otimes_RS$ at the image of $t$ equals the fibre weight of $t$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the spectra maps; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_6a.hex_0e.Def_WeilConjectures_Etale_TraceFlatFibreWeightTensor
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
variable (R S K : Type) [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra R K]
local notation "φ" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))
variable [IsAlgClosed K] [Module.Finite R S]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.fibreWeight_specTensor (t : FibPt φ b) :
    letI : IsFinite φ := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    let e := (isPullback_fibreTensor R S K).isoPullback.symm
    Module.finrank K (Localization.AtPrime ((geometricLift φ b t ≫ e.hom) default).asIdeal) =
      fibreWeight φ b t := by sorry
