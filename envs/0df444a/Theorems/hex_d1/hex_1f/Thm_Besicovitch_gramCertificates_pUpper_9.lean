-- Prove2me | Theorems.hex_d1.hex_1f.Thm_Besicovitch_gramCertificates_pUpper_9
-- name    : Besicovitch.gramCertificates_pUpper_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:22.785628+00:00
-- url     : https://prove2.me/theorems/d11ffc1b-bb76-5580-8df3-3d4d1867fb3e
-- title:
--   Besicovitch: gram Certificates p Upper 9
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L415-L416
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L415-L416

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_9 :
    (gramCertificates 9).pUpper = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_9
