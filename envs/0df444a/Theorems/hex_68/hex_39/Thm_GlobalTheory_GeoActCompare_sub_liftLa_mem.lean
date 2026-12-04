-- Prove2me | Theorems.hex_68.hex_39.Thm_GlobalTheory_GeoActCompare_sub_liftLa_mem
-- name    : GlobalTheory.GeoActCompare.sub_liftLa_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:06:28.621534+00:00
-- url     : https://prove2.me/theorems/6839d578-6a1d-5eaa-91c1-b86bb0b26207
-- title:
--   Geo Act Compare: sub lift La mem
-- statement:
--   The Geo Act Compare construction uses the sub lift La mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeoLevelActionIffGeoAct.lean#L89-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeoLevelActionIffGeoAct.lean#L89-L104

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeModStatement
import Definitions.hex_89.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphismStatement
import Definitions.hex_4f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverseStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProductStatement
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.GeoActCompare.sub_liftLa_mem {r : ℕ} (φ : LaMod Dw l ≃ₗ[𝓞 E] (Fin r → 𝓞 E ⧸ l.Mb)) (Y : Matrix (Fin r) (Fin r) (𝓞 E ⧸ l.Mb))
    (C : Dw.La → Dw.La → Prop)
    (hC : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La),
      ∀ a' ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), C a a' ↔
        φ ((l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)).mkQ a') = Y.mulVec (φ ((l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)).mkQ a)))
    (γ : LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l) (hγ : ∀ q, φ (γ q) = Y.mulVec (φ q)) (f : Dw.La →ₗ[𝓞 E] Dw.La)
    (hf : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), C a (f a)) (x : Dw.La) :
    f x - liftLa γ x ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := by sorry
