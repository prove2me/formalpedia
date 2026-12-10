-- Prove2me | Theorems.hex_4e.hex_80.Thm_P2M_Formalism_L2_Col_mhl_split_bij__a79e6f895d5e
-- name    : P2M_Formalism_L2_Col_mhl_split_bij__a79e6f895d5e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:04:14.652372+00:00
-- url     : https://prove2.me/theorems/4e801251-b5e9-5e83-bbb7-f014989cc911
-- title:
--   P2 M Formalism L2 Col mhl split bij  a79e6f895d5e: P2 M Formalism L2 Col mhl split bij  a79e6f895d5e
-- statement:
--   The P2 M Formalism L2 Col mhl split bij  a79e6f895d5e construction uses the P2 M Formalism L2 Col mhl split bij  a79e6f895d5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L933-L937
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L933-L937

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

theorem P2M_Formalism_L2_Col_mhl_split_bij__a79e6f895d5e (ST SG : Finset (Pl E)) (hov : IsOver v Pb) (hST : ∀ Q ∈ ST, ¬ IsOver v Q)
    (hSG : ∀ Q ∈ SG, ¬ IsOver v Q) (hsp : conjPrime₂ Pb ≠ Pb) (hk : k ≤ n) (x : UAd hc n) :
    Set.BijOn (fun c : UAd hc n ⧸ mhlKv hc n v => decoOf ST SG ((x * c.out : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)))
      (mhlCosets hc v U k) ((decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).heckeSet (conjPrime₂ Pb).asIdeal k) := by sorry

alias «Formalism».«L2».«Col».«mhl_split_bij'» := P2M_Formalism_L2_Col_mhl_split_bij__a79e6f895d5e
