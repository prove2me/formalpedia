-- Prove2me | Theorems.hex_84.hex_99.Thm_GlobalTheory_LvT_Built_ValLat_forms_iff
-- name    : GlobalTheory.LvT.Built.ValLat.forms_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:18:07.446486+00:00
-- url     : https://prove2.me/theorems/8499e82c-e3a5-59f9-af66-82e6469194c1
-- title:
--   Val Lat: forms iff
-- statement:
--   The Val Lat construction uses the forms iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean#L281-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsCoordinatesValueLatticesEqWeylLattices.lean#L281-L308

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)

theorem GlobalTheory.LvT.Built.ValLat.forms_iff (w : D.what₂.places.Pl) (L : (B.I.S i).Cl → Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
    (φ : (B.I.S i).Cl → Fr B.emb D.what₂.embLL (D.R.N i) → ℂ) (hφ : φ ∈ (B.I.S i).Fi B.emb D.what₂.embLL (B.lam i)) :
    (∃ x ∈ locW D.what₂.places w ((B.I.S i).latOf B.emb (B.lam i) (B.lf.fam i) fun c => delAtr B.emb (B.lam i) (L c)),
      (B.I.S i).embF B.emb D.what₂.embLL (B.lam i) (B.lf.fam i) x = φ) ↔
    ∀ c, ∃ F ∈ B.valAt w i (L c), φ c = B.ev i F := by sorry
