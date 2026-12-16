-- Prove2me | Theorems.hex_b8.hex_b5.Thm_GlobalTheory_Transport_LevelDatum_row_of_lat
-- name    : GlobalTheory.Transport.LevelDatum.row_of_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:00:06.033018+00:00
-- url     : https://prove2.me/theorems/b8b58f3b-5a71-5c38-9ac5-9cae7f291ef8
-- title:
--   Level Datum: row of lat
-- statement:
--   The Level Datum construction uses the row of lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PhiTTransport.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PhiTTransport.lean#L59-L84

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_c1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubLtOfHasRes
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.LevelDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
variable {hc : Formalism.BasicNotions.CMData F E}

theorem GlobalTheory.Transport.LevelDatum.row_of_lat {n : ℕ} {g : GL (Fin n) (AfE F E)} {N : Submodule (𝓞 E) (Sp E n)}
    (hg : Formalism.L2.Herm.Carries g (stdLat E n) N) (T : AfE F E → Prop) (h0 : T 0) (hadd : ∀ a b, T a → T b → T (a + b))
    (hmul : ∀ c ∈ RInt F E, ∀ a, T a → T (c * a)) (c : Fin n → AfE F E)
    (h : ∀ z ∈ N, T (c ⬝ᵥ fun j => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (z j))) (s : Fin n) :
    T ((c ᵥ* (g : Matrix (Fin n) (Fin n) (AfE F E))) s) := by sorry
