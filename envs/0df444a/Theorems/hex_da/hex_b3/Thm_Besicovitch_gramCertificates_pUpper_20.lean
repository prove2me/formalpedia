-- Prove2me | Theorems.hex_da.hex_b3.Thm_Besicovitch_gramCertificates_pUpper_20
-- name    : Besicovitch.gramCertificates_pUpper_20
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:52.314407+00:00
-- url     : https://prove2.me/theorems/dab32f35-38b5-502c-b699-0a3e3d55861e
-- title:
--   Besicovitch: gram Certificates p Upper 20
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L547-L548
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L547-L548

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_20 :
    (gramCertificates 20).pUpper = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_20
