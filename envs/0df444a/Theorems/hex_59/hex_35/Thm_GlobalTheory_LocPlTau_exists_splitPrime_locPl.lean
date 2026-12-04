-- Prove2me | Theorems.hex_59.hex_35.Thm_GlobalTheory_LocPlTau_exists_splitPrime_locPl
-- name    : GlobalTheory.LocPlTau.exists_splitPrime_locPl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:03:31.197371+00:00
-- url     : https://prove2.me/theorems/59352f3c-df73-53f2-a229-113f80389e22
-- title:
--   Loc Pl Tau: exists split Prime loc Pl
-- statement:
--   The Loc Pl Tau construction uses the exists split Prime loc Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingSplitPrimeGridLocalTensorPlaces.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingSplitPrimeGridLocalTensorPlaces.lean#L13-L25

import Mathlib
import Definitions.hex_c4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesOverSplitPlaces
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingSplitPrimeGridLocalTensorPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.LocPlTau

theorem GlobalTheory.LocPlTau.exists_splitPrime_locPl : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}
    (_hL : L.Is μ₀) (t : T) (v : HeightOneSpectrum (𝓞 D.host.F)), (∃ w ∈ locPl G t, w.under (𝓞 D.host.F) = v) →
    ∃ τ : D.host.E →ₐ[D.host.F] Fv D.host.F v, ∀ w ∈ locPl G t, w.under (𝓞 D.host.F) = v → splitPrime τ = w := by sorry
