-- Prove2me | Theorems.hex_79.hex_d4.Thm_UpperTheory_V_Cu_SymplecticFlagConjugation_gsp_tn
-- name    : UpperTheory.V.Cu.SymplecticFlagConjugation.gsp_tn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T03:46:09.213763+00:00
-- url     : https://prove2.me/theorems/79d43f24-fff7-5849-80d8-c39d35981df2
-- title:
--   Symplectic Flag Conjugation: gsp tn
-- statement:
--   The Symplectic Flag Conjugation construction uses the gsp tn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FlagConjSmulTensorSymmetricEq.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FlagConjSmulTensorSymmetricEq.lean#L33-L45

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_3c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InertiaActsTriviallyOnRootsOfUnity
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_aa.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_CoefRes
import Definitions.hex_1e.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FlagConjSmulTensorSymmetricEq
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_34.hex_d7.Thm_Formalism_MainNotions_WeightDegreeSizes_h11
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_70.hex_9a.Thm_UpperTheory_V_Z_Bc_IndWeakQ_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.SymplecticFlagConjugation
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Cu.SymplecticFlagConjugation.gsp_tn (d : R) (g t : Matrix (Fin 2) (Fin 2) R) (h00 : t 0 0 * t 0 0 - t 1 0 * t 1 0 = 1)
    (h01 : t 0 0 * t 0 1 - t 1 0 * t 1 1 = 0) (h11 : t 0 1 * t 0 1 - t 1 1 * t 1 1 = -1) :
    IsGSp (d ^ 2 * g.det) (d • tn g t) := by sorry
