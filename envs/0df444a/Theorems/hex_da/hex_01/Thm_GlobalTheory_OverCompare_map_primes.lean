-- Prove2me | Theorems.hex_da.hex_01.Thm_GlobalTheory_OverCompare_map_primes
-- name    : GlobalTheory.OverCompare.map_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:05:03.253037+00:00
-- url     : https://prove2.me/theorems/da01f8e5-192d-5258-a3e8-100774087bb4
-- title:
--   Over Compare: map primes
-- statement:
--   The Over Compare construction uses the map primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L294-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L294-L317

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.OverCompare.map_primes {σ : E →ₐ[F] E} {P Pb : HeightOneSpectrum (𝓞 E)}
    {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
    (hs : GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.IsSplitting σ P Pb s) :
    P.asIdeal.map (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v) = GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.primeOf (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.prP s) ∧
    Pb.asIdeal.map (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.toIntV E v) =
      GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.primeOf (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.prPbar s) := by sorry
