-- Prove2me | Theorems.hex_d9.hex_03.Thm_Formalism_L2_Col_mhl_smul_locP_P
-- name    : Formalism.L2.Col.mhl_smul_locP_P
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:05:30.168496+00:00
-- url     : https://prove2.me/theorems/d9036d4a-e031-5cac-bbe1-de7c7962c9e8
-- title:
--   Col: mhl smul loc P P
-- statement:
--   The Col construction uses the mhl smul loc P P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L398-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L398-L438

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)

theorem Formalism.L2.Col.mhl_smul_locP_P (hov : IsOver v Pb) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {z : Fin n → E}
    (hz : z ∈ localization₂ (conjPrime₂ Pb).asIdeal (Formalism.UG.CS.globLat (x * ((mhlEta hc n v U.hπ0 k : UAd hc n) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) (stdLat E n))) {p : 𝓞 E} (hp : p ∈ (conjPrime₂ Pb).asIdeal) :
    p • z ∈ localization₂ (conjPrime₂ Pb).asIdeal (Formalism.UG.CS.globLat x (stdLat E n)) := by sorry
