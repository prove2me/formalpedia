-- Prove2me | Theorems.hex_d9.hex_e2.Thm_P2M_GlobalTheory_LidxBaseChange_length_localized_eq__a73ca8032a64
-- name    : P2M_GlobalTheory_LidxBaseChange_length_localized_eq__a73ca8032a64
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:16.762818+00:00
-- url     : https://prove2.me/theorems/d9e2f8d6-49cc-5371-b01a-0077ba5b8a3f
-- title:
--   P2 M Global Theory Lidx Base Change length localized eq  a73ca8032a64: P2 M Global Theory Lidx Base Change length localized eq  a73ca8032a64
-- statement:
--   The P2 M Global Theory Lidx Base Change length localized eq  a73ca8032a64 construction uses the P2 M Global Theory Lidx Base Change length localized eq  a73ca8032a64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeIndexNonzeroIffUnderFieldMap.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeIndexNonzeroIffUnderFieldMap.lean#L79-L92

import Mathlib
import Definitions.hex_29.hex_47.Def_Formalism_QuotientMetricDivisors_Statement
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_1b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeIndexNonzeroIffUnderFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.LidxBaseChange

theorem P2M_GlobalTheory_LidxBaseChange_length_localized_eq__a73ca8032a64 {R W : Type*} [CommRing R] (P : Ideal R) [P.IsMaximal] [AddCommGroup W] [Module R W]
    [Module (Localization.AtPrime P) W] [IsScalarTower R (Localization.AtPrime P) W] (X Y : Submodule R W) :
    Module.length R (↥(Formalism.HermitianLatticesTheory.localization₂ P X) ⧸ (Formalism.HermitianLatticesTheory.localization₂ P Y).comap (Formalism.HermitianLatticesTheory.localization₂ P X).subtype) =
      Module.length (Localization.AtPrime P) (↥(Submodule.span (Localization.AtPrime P) (X : Set W)) ⧸
        (Submodule.span (Localization.AtPrime P) (Y : Set W)).comap
          (Submodule.span (Localization.AtPrime P) (X : Set W)).subtype) := by sorry

alias «GlobalTheory».«LidxBaseChange».«length_localized_eq₂» := P2M_GlobalTheory_LidxBaseChange_length_localized_eq__a73ca8032a64
