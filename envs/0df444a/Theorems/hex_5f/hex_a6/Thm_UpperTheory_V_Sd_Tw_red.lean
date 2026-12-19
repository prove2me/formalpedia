-- Prove2me | Theorems.hex_5f.hex_a6.Thm_UpperTheory_V_Sd_Tw_red
-- name    : UpperTheory.V.Sd.Tw.red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:42:03.253461+00:00
-- url     : https://prove2.me/theorems/5fa6e7e8-9fab-50ed-8762-f666d4a81704
-- title:
--   Tw: red
-- statement:
--   The Tw construction uses the red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/RedUnique.lean#L107-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/RedUnique.lean#L107-L142

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_1e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_RedUnique
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal UpperTheory.V.Base

theorem UpperTheory.V.Sd.Tw.red :
    ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), N ≠ 0 →
        ∃ red : ↥(GlobalTheory.Mem.Chr.unitIdl K) →* (𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})ˣ,
          ∀ (a : ↥(GlobalTheory.Mem.Chr.unitIdl K)) (r : 𝓞 K),
            (∀ v : HeightOneSpectrum (𝓞 K), (N : 𝓞 K) ∈ v.asIdeal →
              Valued.v (((a : Ideles K) : AdeleRing (𝓞 K) K).2 v - algebraMap K (v.adicCompletion K) (r : K)) ≤
                Valued.v (N : v.adicCompletion K)) →
            ((red a : (𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})ˣ) : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)}) = Ideal.Quotient.mk _ r := by sorry
